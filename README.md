# Go Password Manager

A secure, local password manager built with Go and the Fyne GUI toolkit.

## Features

- **Secure Storage**: Passwords are encrypted using AES-256-CBC with HMAC-SHA256 for authenticated encryption.
- **Strong Key Derivation**: The master key is derived from your password using Argon2id, a modern and secure key derivation function.
- **Local First**: All your data is stored locally in your user's home directory. No cloud, no servers.
- **User Accounts**: Supports multiple user accounts with password protection and account lockout after multiple failed login attempts.
- **Password Generation**: A built-in password generator to create strong, random passwords.
- **Cross-Platform**: Built with Fyne, it can be compiled for Windows, macOS, and Linux.

## Getting Started

### Prerequisites

- Go 1.16 or later
- A C compiler (like GCC) for Fyne dependencies
- Fyne dependencies. Follow the instructions on the [Fyne website](https://developer.fyne.io/started/) to install them for your operating system.

### Building and Running

1.  **Clone the repository:**
    ```sh
    git clone https://github.com/your-username/go-password-manager.git
    cd go-password-manager
    ```

2.  **Install dependencies:**
    ```sh
    go mod tidy
    ```

3.  **Run the application:**
    ```sh
    go run .
    ```

## How to Use

1.  **Register a new user:**
    -   When you first launch the application, you will be on the login screen.
    -   Enter a desired username and a strong master password.
    -   Click the "Register" button. This will create your user account and log you in.

2.  **Log in:**
    -   On subsequent launches, enter your username and master password to log in.

3.  **Adding a password entry:**
    -   Click the "Add New Entry" or "Clear Form / New" button on the right panel.
    -   Fill in the details for the password entry (Title, Username, Password, URL, Notes).
    -   Click "Save Changes".

4.  **Viewing/Editing a password entry:**
    -   Select an entry from the list on the left.
    -   The details will be displayed on the right.
    -   To view the password, click the "View/Copy Password" button. You can also copy it to the clipboard from the dialog.
    -   To edit, change the details in the form and click "Save Changes".

5.  **Deleting a password entry:**
    -   Select an entry from the list.
    -   Click the "Delete Entry" button and confirm the deletion.

6.  **Generating a password:**
    -   Use the "Password Generator" section on the right.
    -   Choose the desired length and character sets.
    -   Click "Generate".
    -   You can then copy the generated password to the entry form.

7.  **Logging out:**
    -   Click the "Logout" button in the top right corner.

## Security

-   **Encryption**: Your password entries are encrypted with AES-256 and authenticated with HMAC-SHA256. The master key is derived from your password and a unique salt for your user account using Argon2id.
-   **Local Storage**: Your encrypted data is stored in `~/.pass-manager-data`. The user database is `users.json`, and each user's password entries are in a separate `[username]_entries.json` file.
-   **Memory Clearing**: Sensitive data such as the master key and passwords are cleared from memory as soon as they are no longer needed.

## License

This project is licensed under the MIT License - see the [LICENSE](LICENSE) file for details.
